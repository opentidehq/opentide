/* Moves the wall clock of the program it is preloaded into (Linux, glibc) by
 * SHIFT_CLOCK_DAYS days, and of every program that one starts. The nightly's
 * tests-ahead job runs the suites with it (scripts/ci/ahead.sh), so a test with a
 * date in it that expires fails there first (#5025). The monotonic clock, which
 * timeouts read, and files' times are left alone.
 *
 * Some waits take a wall-clock deadline (Python's multiprocessing locks do). The
 * program counts it from the moved clock and the kernel holds it to the real one,
 * so a wait of a second would last SHIFT_CLOCK_DAYS days: those deadlines are moved
 * back.
 */
#define _GNU_SOURCE
#include <pthread.h>
#include <semaphore.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

static time_t shift(void)
{
    const char *days = getenv("SHIFT_CLOCK_DAYS");
    return days ? (time_t)atol(days) * 86400 : 0;
}

int clock_gettime(clockid_t clock, struct timespec *now)
{
    int failed = (int)syscall(SYS_clock_gettime, clock, now);
    if (!failed && (clock == CLOCK_REALTIME || clock == CLOCK_REALTIME_COARSE))
        now->tv_sec += shift();
    return failed;
}

int gettimeofday(struct timeval *restrict now, void *restrict zone)
{
    struct timespec real;
    (void)zone;
    if (clock_gettime(CLOCK_REALTIME, &real))
        return -1;
    now->tv_sec = real.tv_sec;
    now->tv_usec = real.tv_nsec / 1000;
    return 0;
}

time_t time(time_t *out)
{
    struct timespec real;
    if (clock_gettime(CLOCK_REALTIME, &real))
        return (time_t)-1;
    if (out)
        *out = real.tv_sec;
    return real.tv_sec;
}

static struct timespec unshifted(const struct timespec *deadline)
{
    struct timespec real = *deadline;
    real.tv_sec -= shift();
    return real;
}

int sem_timedwait(sem_t *restrict sem, const struct timespec *restrict deadline)
{
    struct timespec real = unshifted(deadline);
    return sem_clockwait(sem, CLOCK_REALTIME, &real);
}

int pthread_mutex_timedlock(pthread_mutex_t *restrict mutex, const struct timespec *restrict deadline)
{
    struct timespec real = unshifted(deadline);
    return pthread_mutex_clocklock(mutex, CLOCK_REALTIME, &real);
}

/* 2001-09-09, in seconds: a machine that has run for longer is not one of ours. */
#define A_DATE 1000000000

/* A condition may count on the monotonic clock instead (pthread_condattr_setclock),
 * and does not say so. Its deadlines are times since the start of the machine, far
 * from any date. */
int pthread_cond_timedwait(pthread_cond_t *restrict cond, pthread_mutex_t *restrict mutex,
                           const struct timespec *restrict deadline)
{
    if (deadline->tv_sec < A_DATE)
        return pthread_cond_clockwait(cond, mutex, CLOCK_MONOTONIC, deadline);
    struct timespec real = unshifted(deadline);
    return pthread_cond_clockwait(cond, mutex, CLOCK_REALTIME, &real);
}
